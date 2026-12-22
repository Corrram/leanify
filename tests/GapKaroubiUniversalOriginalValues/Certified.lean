import GapKaroubiUniversalOriginalValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapKaroubiUniversalOriginalValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapKaroubiUniversalOriginalValues "article.tex" using GapKaroubiUniversalOriginalValues.Proofs
