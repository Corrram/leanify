import GapUnblockJB73.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB73.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB73 "article.tex" using GapUnblockJB73.Proofs
