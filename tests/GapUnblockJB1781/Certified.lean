import GapUnblockJB1781.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1781.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1781 "article.tex" using GapUnblockJB1781.Proofs
