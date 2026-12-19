import GapLiftedGroupCycles.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLiftedGroupCycles.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLiftedGroupCycles "article.tex" using GapLiftedGroupCycles.Proofs
