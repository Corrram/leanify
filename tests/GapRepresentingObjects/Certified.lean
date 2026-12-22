import GapRepresentingObjects.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRepresentingObjects.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRepresentingObjects "article.tex" using GapRepresentingObjects.Proofs
