import GapUnblockJB607.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB607.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB607 "article.tex" using GapUnblockJB607.Proofs
