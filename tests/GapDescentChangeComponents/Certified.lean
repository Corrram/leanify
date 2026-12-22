import GapDescentChangeComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDescentChangeComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDescentChangeComponents "article.tex" using GapDescentChangeComponents.Proofs
