import GapUnblockJB661.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB661.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB661 "article.tex" using GapUnblockJB661.Proofs
