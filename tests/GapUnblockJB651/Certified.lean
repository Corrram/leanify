import GapUnblockJB651.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB651.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB651 "article.tex" using GapUnblockJB651.Proofs
