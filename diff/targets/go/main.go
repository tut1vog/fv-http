// Garden-style echo server on Go's net/http.
package main

import (
	"encoding/base64"
	"encoding/json"
	"io"
	"net/http"
	"os"
)

func b64(s []byte) string { return base64.StdEncoding.EncodeToString(s) }

func main() {
	port := "80"
	if len(os.Args) > 1 {
		port = os.Args[1]
	}
	http.ListenAndServe(":"+port, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		body, err := io.ReadAll(r.Body)
		if err != nil {
			// A framing error in the body (bad chunk, short read) is a reject.
			w.Header().Set("Connection", "close")
			w.WriteHeader(http.StatusBadRequest)
			return
		}
		headers := [][2]string{}
		for k, vs := range r.Header {
			for _, v := range vs {
				headers = append(headers, [2]string{b64([]byte(k)), b64([]byte(v))})
			}
		}
		out, _ := json.Marshal(map[string]any{
			"headers": headers, "body": b64(body), "method": b64([]byte(r.Method)),
			"uri": b64([]byte(r.RequestURI)), "version": b64([]byte(r.Proto)),
		})
		w.Write(out)
	}))
}
