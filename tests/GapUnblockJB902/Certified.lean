import GapUnblockJB902.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB902.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB902 "article.tex" using GapUnblockJB902.Proofs
