import GapUnblockJB612.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB612.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB612 "article.tex" using GapUnblockJB612.Proofs
