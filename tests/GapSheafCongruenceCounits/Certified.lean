import GapSheafCongruenceCounits.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSheafCongruenceCounits.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSheafCongruenceCounits "article.tex" using GapSheafCongruenceCounits.Proofs
