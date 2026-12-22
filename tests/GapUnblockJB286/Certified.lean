import GapUnblockJB286.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB286.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB286 "article.tex" using GapUnblockJB286.Proofs
