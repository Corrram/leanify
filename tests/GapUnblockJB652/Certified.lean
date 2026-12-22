import GapUnblockJB652.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB652.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB652 "article.tex" using GapUnblockJB652.Proofs
