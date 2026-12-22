import GapUnblockJB106.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB106.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB106 "article.tex" using GapUnblockJB106.Proofs
