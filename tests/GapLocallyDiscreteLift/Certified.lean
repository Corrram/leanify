import GapLocallyDiscreteLift.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLocallyDiscreteLift.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLocallyDiscreteLift "article.tex" using GapLocallyDiscreteLift.Proofs
