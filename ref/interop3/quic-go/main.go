package main

import (
	"bytes"
	"context"
	"crypto/tls"
	"crypto/x509"
	"fmt"
	"io"
	"net"
	"net/http"
	"os"
	"strings"
	"sync"
	"time"

	"github.com/quic-go/quic-go"
	"github.com/quic-go/quic-go/http3"
)

func check(err error) {
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
func main() {
	if os.Args[1] == "server" {
		cert, err := tls.LoadX509KeyPair(os.Args[2], os.Args[3])
		check(err)
		mux := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			w.Header().Set("X-Interop", "quic-go")
			switch r.Method {
			case "GET", "HEAD":
				w.Header().Set("Content-Length", "3")
				w.Write([]byte("REF"))
			case "POST":
				b, _ := io.ReadAll(r.Body)
				w.Header().Set("Trailer", "X-End")
				w.Write(b)
				w.Header().Set("X-End", "done")
			default:
				w.WriteHeader(405)
			}
		})
		c, err := net.ListenPacket("udp", "127.0.0.1:0")
		check(err)
		fmt.Println("READY", c.LocalAddr().(*net.UDPAddr).Port)
		s := http3.Server{Handler: mux, TLSConfig: http3.ConfigureTLSConfig(&tls.Config{Certificates: []tls.Certificate{cert}})}
		check(s.Serve(c))
		return
	}
	pem, err := os.ReadFile(os.Args[2])
	check(err)
	pool := x509.NewCertPool()
	pool.AppendCertsFromPEM(pem)
	tr := &http3.Transport{TLSClientConfig: &tls.Config{RootCAs: pool}, QUICConfig: &quic.Config{}}
	defer tr.Close()
	base := "https://" + os.Args[3]
	var wg sync.WaitGroup
	out := make([]string, 24)
	for i := range out {
		wg.Add(1)
		go func() {
			defer wg.Done()
			m, body := "GET", ""
			switch i % 4 {
			case 1:
				m, body = "POST", strings.Repeat("z", 1+i*2000)
			case 2:
				m = "HEAD"
			case 3:
				m = "DELETE"
			}
			ctx, stop := context.WithTimeout(context.Background(), 10*time.Second)
			defer stop()
			req, _ := http.NewRequestWithContext(ctx, m, base+"/a?b", bytes.NewReader([]byte(body)))
			req.Header.Set("X-Interop", "quic-go")
			r, err := tr.RoundTrip(req)
			if err != nil {
				out[i] = err.Error()
				return
			}
			b, err := io.ReadAll(r.Body)
			ok := map[string]bool{"GET": string(b) == "REF" && r.StatusCode == 200, "POST": string(b) == body && r.StatusCode == 200, "HEAD": len(b) == 0 && r.StatusCode == 200, "DELETE": r.StatusCode == 405}[m]
			out[i] = fmt.Sprint(m, " ", r.StatusCode, " ", len(b), " ", ok, " ", err)
		}()
	}
	wg.Wait()
	for _, o := range out {
		fmt.Println(o)
	}
}
