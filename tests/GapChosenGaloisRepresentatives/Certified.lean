import GapChosenGaloisRepresentatives.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapChosenGaloisRepresentatives.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapChosenGaloisRepresentatives "article.tex" using GapChosenGaloisRepresentatives.Proofs
