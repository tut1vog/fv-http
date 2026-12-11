{
  description = "fv-http: a Rocq master spec of HTTP/1.1 message framing";
  inputs.nixpkgs.url = "https://releases.nixos.org/nixpkgs/nixpkgs-27.05pre1138872.9215894a320d/nixexprs.tar.xz";
  outputs = { self, nixpkgs }:
    let
      systems = [ "x86_64-linux" "aarch64-linux" "x86_64-darwin" "aarch64-darwin" ];
      forAll = f: nixpkgs.lib.genAttrs systems (s: f nixpkgs.legacyPackages.${s});
    in {
      devShells = forAll (pkgs: {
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
      });
    };
}
