import GapUnblockJB100.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB100.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB100 "article.tex" using GapUnblockJB100.Proofs
