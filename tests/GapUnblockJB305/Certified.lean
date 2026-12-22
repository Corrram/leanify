import GapUnblockJB305.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB305.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB305 "article.tex" using GapUnblockJB305.Proofs
