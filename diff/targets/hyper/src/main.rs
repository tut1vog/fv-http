// Garden-style echo server on hyper (whose HTTP/1 parser is httparse).
use base64::{engine::general_purpose::STANDARD, Engine as _};
use http_body_util::{BodyExt, Full};
use hyper::{body::Bytes, server::conn::http1, service::service_fn, Request, Response, Version};
use hyper_util::rt::TokioIo;
use tokio::net::TcpListener;

async fn echo(req: Request<hyper::body::Incoming>) -> Result<Response<Full<Bytes>>, hyper::Error> {
    let (parts, body) = req.into_parts();
    let body = body.collect().await?.to_bytes();
    let headers: Vec<String> = parts.headers.iter()
        .map(|(k, v)| format!("[\"{}\",\"{}\"]", STANDARD.encode(k.as_str()), STANDARD.encode(v.as_bytes())))
        .collect();
    let version = match parts.version { Version::HTTP_10 => "1.0", Version::HTTP_11 => "1.1", _ => "?" };
    let out = format!("{{\"headers\":[{}],\"body\":\"{}\",\"method\":\"{}\",\"uri\":\"{}\",\"version\":\"{}\"}}",
        headers.join(","), STANDARD.encode(&body), STANDARD.encode(parts.method.as_str()),
        STANDARD.encode(parts.uri.to_string()), STANDARD.encode(version));
    Ok(Response::new(Full::new(Bytes::from(out))))
}

#[tokio::main(flavor = "current_thread")]
async fn main() {
    let port = std::env::args().nth(1).unwrap_or("80".into());
    let listener = TcpListener::bind(format!("0.0.0.0:{port}")).await.unwrap();
    loop {
        let (stream, _) = listener.accept().await.unwrap();
        tokio::spawn(async move {
            let _ = http1::Builder::new().serve_connection(TokioIo::new(stream), service_fn(echo)).await;
        });
    }
}
