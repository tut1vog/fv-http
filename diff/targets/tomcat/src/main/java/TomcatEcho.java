// Garden-style echo server on embedded Apache Tomcat.  The connector keeps
// every default (Http11NioProtocol), so the profile in docs/tomcat-profile.md
// describes this server.  Usage: java -cp ... TomcatEcho PORT
import java.io.IOException;
import java.io.InputStream;
import java.nio.charset.StandardCharsets;
import java.util.Base64;
import java.util.Collections;

import jakarta.servlet.http.HttpServlet;
import jakarta.servlet.http.HttpServletRequest;
import jakarta.servlet.http.HttpServletResponse;

import org.apache.catalina.Context;
import org.apache.catalina.connector.Connector;
import org.apache.catalina.startup.Tomcat;

public class TomcatEcho {
    static String b64(String s) {
        return Base64.getEncoder().encodeToString(s.getBytes(StandardCharsets.ISO_8859_1));
    }

    static String b64(byte[] b) {
        return Base64.getEncoder().encodeToString(b);
    }

    public static class Echo extends HttpServlet {
        @Override
        protected void service(HttpServletRequest req, HttpServletResponse resp) throws IOException {
            byte[] body;
            try (InputStream in = req.getInputStream()) {
                body = in.readAllBytes();
            }
            StringBuilder hs = new StringBuilder();
            for (String n : Collections.list(req.getHeaderNames())) {
                for (String v : Collections.list(req.getHeaders(n))) {
                    if (hs.length() > 0) hs.append(',');
                    hs.append("[\"").append(b64(n)).append("\",\"").append(b64(v)).append("\"]");
                }
            }
            String uri = req.getRequestURI();
            if (req.getQueryString() != null) uri = uri + "?" + req.getQueryString();
            String json = "{\"headers\":[" + hs + "],\"body\":\"" + b64(body) + "\",\"method\":\"" +
                    b64(req.getMethod()) + "\",\"uri\":\"" + b64(uri) + "\",\"version\":\"" +
                    b64(req.getProtocol()) + "\"}";
            byte[] out = json.getBytes(StandardCharsets.ISO_8859_1);
            resp.setStatus(200);
            // HEAD responses carry no body, so the JSON also goes in a header.
            resp.setHeader("X-Echo", b64(out));
            resp.setContentType("application/json");
            resp.setContentLength(out.length);
            resp.getOutputStream().write(out);
        }
    }

    public static void main(String[] args) throws Exception {
        int port = Integer.parseInt(args.length > 0 ? args[0] : "8015");
        Tomcat tomcat = new Tomcat();
        tomcat.setBaseDir(System.getProperty("java.io.tmpdir") + "/tomcat-echo-" + port);
        Connector c = new Connector("HTTP/1.1");
        c.setPort(port);
        c.setProperty("address", "127.0.0.1");
        tomcat.getService().addConnector(c);
        tomcat.setConnector(c);
        Context ctx = tomcat.addContext("", null);
        Tomcat.addServlet(ctx, "echo", new Echo());
        ctx.addServletMappingDecoded("/", "echo");
        // Requests whose target is not a path ("*", "a", authority-form) still
        // reach the servlet when Tomcat accepts them at the protocol level.
        tomcat.start();
        tomcat.getServer().await();
    }
}
