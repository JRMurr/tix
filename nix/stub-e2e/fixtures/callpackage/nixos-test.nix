# testers.runNixOSTest's test script is Python.
{ testers, writers }:
{
  test = testers.runNixOSTest {
    name = "hello";
    nodes.machine = { };
    testScript = ''
      machine.wait_for_unit("multi-user.target")
    '';
  };
  lua = writers.writeLua "hello" { } ''print("hello")'';
  fish = writers.writeFish "hello" ''echo hello'';
}
