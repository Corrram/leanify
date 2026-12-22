import GapUnblockJB1105.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1105.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1105 "article.tex" using GapUnblockJB1105.Proofs
