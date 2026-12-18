import GapGaloisRepresentatives.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGaloisRepresentatives.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGaloisRepresentatives "article.tex" using GapGaloisRepresentatives.Proofs
