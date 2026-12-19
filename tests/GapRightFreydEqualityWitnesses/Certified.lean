import GapRightFreydEqualityWitnesses.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRightFreydEqualityWitnesses.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRightFreydEqualityWitnesses "article.tex" using GapRightFreydEqualityWitnesses.Proofs
