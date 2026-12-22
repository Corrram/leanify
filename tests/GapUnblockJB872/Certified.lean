import GapUnblockJB872.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB872.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB872 "article.tex" using GapUnblockJB872.Proofs
