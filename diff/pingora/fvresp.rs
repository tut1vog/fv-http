// fv-http witness probe: Pingora's HTTP/1 client session reading an upstream response.
use pingora_core::protocols::http::v1::client::HttpSession;
use pingora_core::protocols::l4::stream::Stream;
use pingora_http::RequestHeader;
use tokio::io::{AsyncReadExt, AsyncWriteExt};

fn show(b: &[u8]) -> String {
    b.iter().map(|&c| if (0x20..0x7f).contains(&c) && c != b'\\' { (c as char).to_string() } else { format!("\\x{:02x}", c) }).collect()
}

#[tokio::main(flavor = "current_thread")]
async fn main() {
    for path in std::env::args().skip(1) {
        let resp = std::fs::read(&path).unwrap();
        let name = std::path::Path::new(&path).file_name().unwrap().to_string_lossy().to_string();
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let server = tokio::spawn(async move {
            let (mut s, _) = listener.accept().await.unwrap();
            let mut buf = Vec::new();
            let mut tmp = [0u8; 1024];
            while !buf.windows(4).any(|w| w == b"\r\n\r\n") {
                let n = s.read(&mut tmp).await.unwrap();
                if n == 0 { break; }
                buf.extend_from_slice(&tmp[..n]);
            }
            s.write_all(&resp).await.unwrap();
            s.shutdown().await.unwrap();
            buf
        });
        let tcp = tokio::net::TcpStream::connect(addr).await.unwrap();
        let mut c = HttpSession::new(Box::new(Stream::from(tcp)));
        let method = if name.starts_with("head_") { "HEAD" } else if name.starts_with("connect_") { "CONNECT" } else { "GET" };
        let target: &[u8] = if method == "CONNECT" { b"a:1" } else { b"/" };
        let mut req = RequestHeader::build(method, target, None).unwrap();
        req.insert_header("Host", if method == "CONNECT" { "a:1" } else { "a" }).unwrap();
        if name.starts_with("upg_") {
            req.insert_header("Connection", "upgrade").unwrap();
            req.insert_header("Upgrade", "websocket").unwrap();
        }
        c.write_request_header(Box::new(req)).await.unwrap();
        let _ = c.finish_body().await;
        print!("{name}: ");
        let mut codes = Vec::new();
        loop {
            match c.read_response().await {
                Err(e) => { println!("REJECT read_response: {e} (after {:?})", codes); break; }
                Ok(_) => {}
            }
            let h = c.resp_header().unwrap();
            let code = h.status.as_u16();
            codes.push(code);
            if (100..200).contains(&code) && code != 101 { continue; }
            let hdrs: Vec<String> = h.headers.iter().map(|(k, v)| format!("{}={}", k, show(v.as_bytes()))).collect();
            let mut body = Vec::new();
            let mut berr = None;
            loop {
                match c.read_body_bytes().await {
                    Ok(Some(b)) => body.extend_from_slice(&b),
                    Ok(None) => break,
                    Err(e) => { berr = Some(e.to_string()); break; }
                }
            }
            c.respect_keepalive();
            println!("ACCEPT codes={:?} headers=[{}] body={} body_err={:?} upgraded={} reuse={}",
                     codes, hdrs.join(", "), show(&body), berr, c.was_upgraded(), c.will_keepalive());
            break;
        }
        let _ = server.await;
    }
}
