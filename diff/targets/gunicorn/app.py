"""Garden-style echo WSGI app for gunicorn."""
import base64, json

def b64(b):
    return base64.b64encode(b if isinstance(b, bytes) else b.encode("latin1")).decode()

def app(environ, start_response):
    body = environ["wsgi.input"].read()
    headers = [[b64(k[5:].replace("_", "-")), b64(v)] for k, v in environ.items() if k.startswith("HTTP_")]
    for k in ("CONTENT_LENGTH", "CONTENT_TYPE"):
        if environ.get(k):
            headers.append([b64(k.replace("_", "-")), b64(environ[k])])
    out = json.dumps({"headers": headers, "body": b64(body), "method": b64(environ["REQUEST_METHOD"]),
                      "uri": b64(environ.get("RAW_URI", environ["PATH_INFO"])),
                      "version": b64(environ["SERVER_PROTOCOL"])}).encode()
    start_response("200 OK", [("Content-Length", str(len(out)))])
    return [out]
