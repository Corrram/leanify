import GapUnblockJB193.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB193.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB193 "article.tex" using GapUnblockJB193.Proofs
