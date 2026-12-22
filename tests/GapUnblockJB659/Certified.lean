import GapUnblockJB659.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB659.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB659 "article.tex" using GapUnblockJB659.Proofs
