import GapUnblockJB1063.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1063.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1063 "article.tex" using GapUnblockJB1063.Proofs
