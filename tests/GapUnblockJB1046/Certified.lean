import GapUnblockJB1046.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1046.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1046 "article.tex" using GapUnblockJB1046.Proofs
