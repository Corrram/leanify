import GapExhaustionsAndEnumerations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapExhaustionsAndEnumerations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapExhaustionsAndEnumerations "article.tex" using GapExhaustionsAndEnumerations.Proofs
