import GapUnblockJB110.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB110.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB110 "article.tex" using GapUnblockJB110.Proofs
