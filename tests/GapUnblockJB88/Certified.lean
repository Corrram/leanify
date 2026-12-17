import GapUnblockJB88.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB88.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB88 "article.tex" using GapUnblockJB88.Proofs
