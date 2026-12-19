{
  description = "fv-http: a Rocq master spec of HTTP/1.1 message framing";
  inputs.nixpkgs.url = "https://releases.nixos.org/nixpkgs/nixpkgs-27.05pre1138872.9215894a320d/nixexprs.tar.xz";
  outputs = { self, nixpkgs }:
    let
      systems = [ "x86_64-linux" "aarch64-linux" "x86_64-darwin" "aarch64-darwin" ];
      forAll = f: nixpkgs.lib.genAttrs systems (s: f nixpkgs.legacyPackages.${s});
      hapTc = pkgs: let
            cp = pkgs.coqPackages_9_1.overrideScope (self: super: {
              compcert = super.compcert.overrideAttrs (o: { patches = [ ./implementations/haproxy/compcert-8135de0.patch ]; });
            });
          in rec {
            paths = [ cp.coq cp.stdlib cp.flocq cp.compcert cp.VST ];
            env = pkgs.buildEnv { name = "haproxy-vst-toolchain"; inherit paths; pathsToLink = [ "/bin" "/lib" ]; };
          };
      nginxTc = pkgs: let
              cp = pkgs.coqPackages_9_1;
              darwinCc = pkgs.runCommand "darwin-cc" { } ''
                mkdir -p $out/bin
                cat > $out/bin/cc <<EOF
              #!${pkgs.runtimeShell}
              exec ${pkgs.llvmPackages.clang-unwrapped}/bin/clang -target arm64-apple-macos11 "\$@"
              EOF
                chmod +x $out/bin/cc
                ln -s ${pkgs.binutils-unwrapped}/bin/ar $out/bin/ar
              '';
              compcert = (cp.compcert.override { tools = darwinCc; }).overrideAttrs (o: {
                configurePhase = ''
                  ./configure -clightgen -no-runtime-lib \
                  -prefix $out \
                  -coqdevdir $lib/lib/coq/${cp.coq.coq-version}/user-contrib/compcert/ \
                  -toolprefix ${darwinCc}/bin/ \
                  -use-external-Flocq -use-external-MenhirLib \
                  arm64-macosx
                '';
                postInstall = ''
                  mv $out/share/man/ $man/share/ || true
                  mkdir -p $doc/share/doc/compcert
                '';
                installTargets = "install";
              });
              vst = (cp.VST.override { inherit compcert; }).overrideAttrs (o: { doCheck = false; });
              # ngx_http_proxy_create_request-proof was generated with clightgen
              # configured for x86_64-linux (its result.json); only that binary
              # of this second build is used.
              clightgenX86 = pkgs.writeShellScriptBin "clightgen-x86_64-linux" ''exec ${cp.compcert}/bin/clightgen "$@"'';
          in {
            paths = [ cp.coq cp.stdlib cp.flocq compcert compcert.lib vst clightgenX86 ];
            env = pkgs.buildEnv {
              name = "nginx-vst-toolchain";
              paths = [ cp.coq cp.stdlib cp.flocq compcert compcert.lib vst clightgenX86 ];
              pathsToLink = [ "/bin" "/lib" "/share" ];
            };
            desc = "rocq ${cp.coq.version}, VST ${vst.version}, CompCert ${compcert.version} arm64-macosx";
          };
    in {
      devShells = nixpkgs.lib.foldl' nixpkgs.lib.recursiveUpdate { } [
        (forAll (pkgs: {
          default = pkgs.mkShell {
            packages = [
              pkgs.rocq-core pkgs.rocqPackages.stdlib pkgs.rocqPackages.stdpp
              pkgs.dune_3 pkgs.rocq-core.ocamlPackages.ocaml pkgs.rocq-core.ocamlPackages.findlib
              pkgs.rocq-core.ocamlPackages.zarith
            ];
            # dune locates rocq-runtime through findlib
            shellHook = ''
              export OCAMLPATH=${pkgs.rocq-core}/lib''${OCAMLPATH:+:$OCAMLPATH}
            '';
          };
        }))
        (forAll (pkgs: {
          # vst/: VST proofs of curl's C code.  The toolchain only: CompCert
          # (clightgen and its Rocq library, INRIA non-commercial licence) and
          # VST are built from source by vst/setup.sh into vst/_deps.
          vst = let r = pkgs.rocqPackages_9_2; o = r.rocq-core.ocamlPackages; in pkgs.mkShell {
            packages = [ r.rocq-core pkgs.coqPackages_9_2.coq r.stdlib o.ocaml o.findlib o.menhir o.menhirLib pkgs.gnumake pkgs.which ];
          };
        }))
        (forAll (pkgs: {
          # implementations/haproxy/: VST and Clight proofs of HAProxy's C code
          # (Rocq 9.1.1, VST 2.17, CompCert 3.18 for x86_64-linux).  The CompCert
          # patch is fetched from github.com/AbsInt/CompCert/commit/...patch in
          # nixpkgs, which some environments cannot reach; the same commit,
          # exported with git format-patch, is vendored there.  Was
          # haproxy-c/flake.nix, with the same nixpkgs.
          haproxy = pkgs.mkShell {
            packages = (hapTc pkgs).paths ++ [ pkgs.gnumake pkgs.gcc pkgs.python3 ];
          };
        }))
        (forAll (pkgs: {
          # implementations/nginx/: VST proofs of nginx's C code, ported from
          # fv-nginx (docs/nginx-port.md).  The toolchain those proofs were
          # checked with: Rocq 9.1.1, VST 2.17, CompCert 3.18 configured for
          # arm64-macosx (signed char, Apple va_list), its C preprocessor clang
          # targeting arm64-apple-macos11, no runtime library; only clightgen
          # and the Rocq library are used.  CompCert: INRIA non-commercial licence.
          nginx = let t = nginxTc pkgs; in pkgs.mkShell {
            packages = t.paths ++ [ pkgs.gnumake pkgs.python3 ];
            shellHook = "export FV_NGINX_TOOLCHAIN='${t.desc}'";
          };
        }))
      ];
      # The same toolchain as one store path, for the CI's binary cache.
      packages = forAll (pkgs: { nginx-toolchain = (nginxTc pkgs).env; haproxy-toolchain = (hapTc pkgs).env; });
    };
}
