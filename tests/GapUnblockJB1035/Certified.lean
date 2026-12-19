import GapUnblockJB1035.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1035.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1035 "article.tex" using GapUnblockJB1035.Proofs
