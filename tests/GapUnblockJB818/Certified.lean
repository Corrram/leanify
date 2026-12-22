import GapUnblockJB818.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB818.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB818 "article.tex" using GapUnblockJB818.Proofs
