import GapCuspOrbitRepresentatives.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCuspOrbitRepresentatives.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCuspOrbitRepresentatives "article.tex" using GapCuspOrbitRepresentatives.Proofs
