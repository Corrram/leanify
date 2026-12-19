import GapUnblockJB821.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB821.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB821 "article.tex" using GapUnblockJB821.Proofs
