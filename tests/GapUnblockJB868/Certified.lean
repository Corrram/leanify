import GapUnblockJB868.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB868.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB868 "article.tex" using GapUnblockJB868.Proofs
