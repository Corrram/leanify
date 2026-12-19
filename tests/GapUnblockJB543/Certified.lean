import GapUnblockJB543.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB543.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB543 "article.tex" using GapUnblockJB543.Proofs
