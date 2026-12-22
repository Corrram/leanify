import GapUnblockJB1143.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1143.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1143 "article.tex" using GapUnblockJB1143.Proofs
