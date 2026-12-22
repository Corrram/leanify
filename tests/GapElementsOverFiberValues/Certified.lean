import GapElementsOverFiberValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapElementsOverFiberValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapElementsOverFiberValues "article.tex" using GapElementsOverFiberValues.Proofs
