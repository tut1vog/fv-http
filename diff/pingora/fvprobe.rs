// fv-http witness probe: feed raw request bytes to Pingora's HTTP/1 server session.
use pingora_core::protocols::http::v1::server::HttpSession;
use tokio_test::io::Builder;

fn show(b: &[u8]) -> String {
    b.iter().map(|&c| if (0x20..0x7f).contains(&c) && c != b'\\' { (c as char).to_string() } else { format!("\\x{:02x}", c) }).collect()
}

#[tokio::main(flavor = "current_thread")]
async fn main() {
    for path in std::env::args().skip(1) {
        let input = std::fs::read(&path).unwrap();
        let mock = Builder::new().read(&input).build();
        let mut s = HttpSession::new(Box::new(mock));
        print!("{path}: ");
        match s.read_request().await {
            Err(e) => { println!("REJECT read_request: {e}"); continue; }
            Ok(None) => { println!("NONE"); continue; }
            Ok(Some(_)) => {}
        }
        if let Err(e) = s.validate_request() { println!("REJECT validate: {e}"); continue; }
        let h = s.req_header();
        let m = h.method.as_str().to_string();
        let raw = show(h.raw_path());
        let ver = format!("{:?}", h.version);
        let hdrs: Vec<String> = h.headers.iter().map(|(k, v)| format!("{}={}", k, show(v.as_bytes()))).collect();
        let ka = s.will_keepalive();
        let mut body = Vec::new();
        let mut berr = None;
        loop {
            match s.read_body_bytes().await {
                Ok(Some(b)) => body.extend_from_slice(&b),
                Ok(None) => break,
                Err(e) => { berr = Some(e.to_string()); break; }
            }
        }
        println!("ACCEPT method={m} target={raw} version={ver} headers=[{}] keepalive={ka} body={} body_err={:?}",
                 hdrs.join(", "), show(&body), berr);
    }
}
