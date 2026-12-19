import GapUnblockJB403.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB403.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB403 "article.tex" using GapUnblockJB403.Proofs
