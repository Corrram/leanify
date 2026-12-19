import GapOppositeFullCarriers.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOppositeFullCarriers.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOppositeFullCarriers "article.tex" using GapOppositeFullCarriers.Proofs
