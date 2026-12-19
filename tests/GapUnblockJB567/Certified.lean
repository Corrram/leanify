import GapUnblockJB567.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB567.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB567 "article.tex" using GapUnblockJB567.Proofs
