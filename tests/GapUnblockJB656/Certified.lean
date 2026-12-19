import GapUnblockJB656.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB656.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB656 "article.tex" using GapUnblockJB656.Proofs
