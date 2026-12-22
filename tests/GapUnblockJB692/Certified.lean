import GapUnblockJB692.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB692.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB692 "article.tex" using GapUnblockJB692.Proofs
