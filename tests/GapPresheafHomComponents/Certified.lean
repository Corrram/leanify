import GapPresheafHomComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPresheafHomComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPresheafHomComponents "article.tex" using GapPresheafHomComponents.Proofs
