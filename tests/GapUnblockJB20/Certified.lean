import GapUnblockJB20.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB20.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB20 "article.tex" using GapUnblockJB20.Proofs
