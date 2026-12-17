import GapPointedGaloisObjects.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPointedGaloisObjects.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPointedGaloisObjects "article.tex" using GapPointedGaloisObjects.Proofs
