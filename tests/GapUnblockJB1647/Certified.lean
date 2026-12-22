import GapUnblockJB1647.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1647.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1647 "article.tex" using GapUnblockJB1647.Proofs
