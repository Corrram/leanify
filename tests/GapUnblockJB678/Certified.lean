import GapUnblockJB678.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB678.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB678 "article.tex" using GapUnblockJB678.Proofs
