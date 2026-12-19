import GapInitialIterationObject.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapInitialIterationObject.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapInitialIterationObject "article.tex" using GapInitialIterationObject.Proofs
