import GapUnblockJB968.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB968.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB968 "article.tex" using GapUnblockJB968.Proofs
