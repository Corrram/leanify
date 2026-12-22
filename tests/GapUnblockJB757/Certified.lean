import GapUnblockJB757.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB757.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB757 "article.tex" using GapUnblockJB757.Proofs
