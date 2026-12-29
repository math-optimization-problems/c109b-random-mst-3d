module

public import Poisson109b.CertCore
public import Poisson109b.IsoShard0
public import Poisson109b.IsoShard1
public import Poisson109b.IsoShard2
public import Poisson109b.IsoShard3


@[expose] public section

namespace Poisson109b

private theorem isoStitch_01 : sumSpan isoPanelLo 0 48 = 2432935170484 :=
  sumSpan_sMid_eq isoPanelLo 0 24 24 48
    2408085767338 24849403146 2432935170484 rfl rfl isoShard_0 isoShard_1

private theorem isoStitch_23 : sumSpan isoPanelLo 48 48 = 14367818 :=
  sumSpan_sMid_eq isoPanelLo 48 24 24 48
    14367818 0 14367818 rfl rfl isoShard_2 isoShard_3

theorem iso_sum_eq : sumSpan isoPanelLo 0 N2 = isoTotalLo :=
  sumSpan_sMid_eq isoPanelLo 0 48 48 N2
    2432935170484 14367818 isoTotalLo rfl rfl isoStitch_01 isoStitch_23

end Poisson109b
