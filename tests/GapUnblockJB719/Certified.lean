import GapUnblockJB719.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB719.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB719 "article.tex" using GapUnblockJB719.Proofs
